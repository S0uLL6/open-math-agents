module
public import TrillionPrimes45
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr329227033 : Nat.Prime 329227033 :=
  certified_prime (a:=5) (f:=[(2,3),(3,1),(17,1),(806929,1)]) (.cons pr2 (.cons pr3 (.cons pr17 (.cons pr806929 .nil)))) (by decide +kernel)
theorem pr338125061 : Nat.Prime 338125061 :=
  certified_prime (a:=2) (f:=[(2,2),(5,1),(7,1),(13,2),(31,1),(461,1)]) (.cons pr2 (.cons pr5 (.cons pr7 (.cons pr13 (.cons pr31 (.cons pr461 .nil)))))) (by decide +kernel)
theorem pr354911411 : Nat.Prime 354911411 :=
  certified_prime (a:=2) (f:=[(2,1),(5,1),(7,2),(724309,1)]) (.cons pr2 (.cons pr5 (.cons pr7 (.cons pr724309 .nil)))) (by decide +kernel)
theorem pr393880433 : Nat.Prime 393880433 :=
  certified_prime (a:=3) (f:=[(2,4),(11,1),(2237957,1)]) (.cons pr2 (.cons pr11 (.cons pr2237957 .nil))) (by decide +kernel)
theorem pr417542837 : Nat.Prime 417542837 :=
  certified_prime (a:=2) (f:=[(2,2),(211,1),(494719,1)]) (.cons pr2 (.cons pr211 (.cons pr494719 .nil))) (by decide +kernel)
theorem pr446011667 : Nat.Prime 446011667 :=
  certified_prime (a:=2) (f:=[(2,1),(1621,1),(137573,1)]) (.cons pr2 (.cons pr1621 (.cons pr137573 .nil))) (by decide +kernel)
theorem pr472544939 : Nat.Prime 472544939 :=
  certified_prime (a:=2) (f:=[(2,1),(236272469,1)]) (.cons pr2 (.cons pr236272469 .nil)) (by decide +kernel)
theorem pr566091731 : Nat.Prime 566091731 :=
  certified_prime (a:=2) (f:=[(2,1),(5,1),(56609173,1)]) (.cons pr2 (.cons pr5 (.cons pr56609173 .nil))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
