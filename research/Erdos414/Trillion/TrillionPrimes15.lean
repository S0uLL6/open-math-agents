module
public import TrillionPrimes14
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr229547 : Nat.Prime 229547 :=
  certified_prime (a:=2) (f:=[(2,1),(114773,1)]) (.cons pr2 (.cons pr114773 .nil)) (by decide +kernel)
theorem pr233921 : Nat.Prime 233921 :=
  certified_prime (a:=3) (f:=[(2,6),(5,1),(17,1),(43,1)]) (.cons pr2 (.cons pr5 (.cons pr17 (.cons pr43 .nil)))) (by decide +kernel)
theorem pr237911 : Nat.Prime 237911 :=
  certified_prime (a:=7) (f:=[(2,1),(5,1),(37,1),(643,1)]) (.cons pr2 (.cons pr5 (.cons pr37 (.cons pr643 .nil)))) (by decide +kernel)
theorem pr250109 : Nat.Prime 250109 :=
  certified_prime (a:=2) (f:=[(2,2),(31,1),(2017,1)]) (.cons pr2 (.cons pr31 (.cons pr2017 .nil))) (by decide +kernel)
theorem pr250693 : Nat.Prime 250693 :=
  certified_prime (a:=2) (f:=[(2,2),(3,1),(13,1),(1607,1)]) (.cons pr2 (.cons pr3 (.cons pr13 (.cons pr1607 .nil)))) (by decide +kernel)
theorem pr259411 : Nat.Prime 259411 :=
  certified_prime (a:=2) (f:=[(2,1),(3,1),(5,1),(8647,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr8647 .nil)))) (by decide +kernel)
theorem pr264343 : Nat.Prime 264343 :=
  certified_prime (a:=3) (f:=[(2,1),(3,1),(13,1),(3389,1)]) (.cons pr2 (.cons pr3 (.cons pr13 (.cons pr3389 .nil)))) (by decide +kernel)
theorem pr267143 : Nat.Prime 267143 :=
  certified_prime (a:=5) (f:=[(2,1),(133571,1)]) (.cons pr2 (.cons pr133571 .nil)) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
