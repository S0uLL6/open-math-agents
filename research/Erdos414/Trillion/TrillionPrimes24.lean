module
public import TrillionPrimes23
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr1230949 : Nat.Prime 1230949 :=
  certified_prime (a:=2) (f:=[(2,2),(3,2),(31,1),(1103,1)]) (.cons pr2 (.cons pr3 (.cons pr31 (.cons pr1103 .nil)))) (by decide +kernel)
theorem pr1239179 : Nat.Prime 1239179 :=
  certified_prime (a:=2) (f:=[(2,1),(619589,1)]) (.cons pr2 (.cons pr619589 .nil)) (by decide +kernel)
theorem pr1291883 : Nat.Prime 1291883 :=
  certified_prime (a:=2) (f:=[(2,1),(645941,1)]) (.cons pr2 (.cons pr645941 .nil)) (by decide +kernel)
theorem pr1399129 : Nat.Prime 1399129 :=
  certified_prime (a:=11) (f:=[(2,3),(3,1),(97,1),(601,1)]) (.cons pr2 (.cons pr3 (.cons pr97 (.cons pr601 .nil)))) (by decide +kernel)
theorem pr1441981 : Nat.Prime 1441981 :=
  certified_prime (a:=11) (f:=[(2,2),(3,2),(5,1),(8011,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr8011 .nil)))) (by decide +kernel)
theorem pr1474523 : Nat.Prime 1474523 :=
  certified_prime (a:=2) (f:=[(2,1),(7,1),(105323,1)]) (.cons pr2 (.cons pr7 (.cons pr105323 .nil))) (by decide +kernel)
theorem pr1496227 : Nat.Prime 1496227 :=
  certified_prime (a:=3) (f:=[(2,1),(3,1),(29,1),(8599,1)]) (.cons pr2 (.cons pr3 (.cons pr29 (.cons pr8599 .nil)))) (by decide +kernel)
theorem pr1542451 : Nat.Prime 1542451 :=
  certified_prime (a:=11) (f:=[(2,1),(3,1),(5,2),(7,1),(13,1),(113,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr7 (.cons pr13 (.cons pr113 .nil)))))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
