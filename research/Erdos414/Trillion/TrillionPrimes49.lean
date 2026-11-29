module
public import TrillionPrimes48
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr1283141257 : Nat.Prime 1283141257 :=
  certified_prime (a:=7) (f:=[(2,3),(3,1),(5501,1),(9719,1)]) (.cons pr2 (.cons pr3 (.cons pr5501 (.cons pr9719 .nil)))) (by decide +kernel)
theorem pr1289755387 : Nat.Prime 1289755387 :=
  certified_prime (a:=5) (f:=[(2,1),(3,4),(73,1),(191,1),(571,1)]) (.cons pr2 (.cons pr3 (.cons pr73 (.cons pr191 (.cons pr571 .nil))))) (by decide +kernel)
theorem pr1334466907 : Nat.Prime 1334466907 :=
  certified_prime (a:=2) (f:=[(2,1),(3,1),(10631,1),(20921,1)]) (.cons pr2 (.cons pr3 (.cons pr10631 (.cons pr20921 .nil)))) (by decide +kernel)
theorem pr1384301771 : Nat.Prime 1384301771 :=
  certified_prime (a:=2) (f:=[(2,1),(5,1),(138430177,1)]) (.cons pr2 (.cons pr5 (.cons pr138430177 .nil))) (by decide +kernel)
theorem pr1401750953 : Nat.Prime 1401750953 :=
  certified_prime (a:=3) (f:=[(2,3),(7,1),(67,1),(547,1),(683,1)]) (.cons pr2 (.cons pr7 (.cons pr67 (.cons pr547 (.cons pr683 .nil))))) (by decide +kernel)
theorem pr1465373617 : Nat.Prime 1465373617 :=
  certified_prime (a:=5) (f:=[(2,4),(3,1),(7,2),(17,1),(67,1),(547,1)]) (.cons pr2 (.cons pr3 (.cons pr7 (.cons pr17 (.cons pr67 (.cons pr547 .nil)))))) (by decide +kernel)
theorem pr1489360387 : Nat.Prime 1489360387 :=
  certified_prime (a:=5) (f:=[(2,1),(3,1),(248226731,1)]) (.cons pr2 (.cons pr3 (.cons pr248226731 .nil))) (by decide +kernel)
theorem pr1532695529 : Nat.Prime 1532695529 :=
  certified_prime (a:=3) (f:=[(2,3),(7,1),(13,1),(23,1),(239,1),(383,1)]) (.cons pr2 (.cons pr7 (.cons pr13 (.cons pr23 (.cons pr239 (.cons pr383 .nil)))))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
