module
public import TrillionPrimes17
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr416147 : Nat.Prime 416147 :=
  certified_prime (a:=2) (f:=[(2,1),(208073,1)]) (.cons pr2 (.cons pr208073 .nil)) (by decide +kernel)
theorem pr419189 : Nat.Prime 419189 :=
  certified_prime (a:=2) (f:=[(2,2),(7,1),(11,1),(1361,1)]) (.cons pr2 (.cons pr7 (.cons pr11 (.cons pr1361 .nil)))) (by decide +kernel)
theorem pr432527 : Nat.Prime 432527 :=
  certified_prime (a:=5) (f:=[(2,1),(216263,1)]) (.cons pr2 (.cons pr216263 .nil)) (by decide +kernel)
theorem pr447217 : Nat.Prime 447217 :=
  certified_prime (a:=15) (f:=[(2,4),(3,1),(7,1),(11,3)]) (.cons pr2 (.cons pr3 (.cons pr7 (.cons pr11 .nil)))) (by decide +kernel)
theorem pr455263 : Nat.Prime 455263 :=
  certified_prime (a:=17) (f:=[(2,1),(3,1),(23,1),(3299,1)]) (.cons pr2 (.cons pr3 (.cons pr23 (.cons pr3299 .nil)))) (by decide +kernel)
theorem pr457507 : Nat.Prime 457507 :=
  certified_prime (a:=2) (f:=[(2,1),(3,2),(7,1),(3631,1)]) (.cons pr2 (.cons pr3 (.cons pr7 (.cons pr3631 .nil)))) (by decide +kernel)
theorem pr466649 : Nat.Prime 466649 :=
  certified_prime (a:=3) (f:=[(2,3),(7,1),(13,1),(641,1)]) (.cons pr2 (.cons pr7 (.cons pr13 (.cons pr641 .nil)))) (by decide +kernel)
theorem pr470453 : Nat.Prime 470453 :=
  certified_prime (a:=2) (f:=[(2,2),(337,1),(349,1)]) (.cons pr2 (.cons pr337 (.cons pr349 .nil))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
