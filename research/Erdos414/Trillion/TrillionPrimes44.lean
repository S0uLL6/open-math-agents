module
public import TrillionPrimes43
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr197718329 : Nat.Prime 197718329 :=
  certified_prime (a:=3) (f:=[(2,3),(241,1),(102551,1)]) (.cons pr2 (.cons pr241 (.cons pr102551 .nil))) (by decide +kernel)
theorem pr198936629 : Nat.Prime 198936629 :=
  certified_prime (a:=2) (f:=[(2,2),(11,1),(1933,1),(2339,1)]) (.cons pr2 (.cons pr11 (.cons pr1933 (.cons pr2339 .nil)))) (by decide +kernel)
theorem pr201216361 : Nat.Prime 201216361 :=
  certified_prime (a:=13) (f:=[(2,3),(3,1),(5,1),(37,1),(45319,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr37 (.cons pr45319 .nil))))) (by decide +kernel)
theorem pr212946847 : Nat.Prime 212946847 :=
  certified_prime (a:=3) (f:=[(2,1),(3,1),(7,2),(724309,1)]) (.cons pr2 (.cons pr3 (.cons pr7 (.cons pr724309 .nil)))) (by decide +kernel)
theorem pr216821963 : Nat.Prime 216821963 :=
  certified_prime (a:=2) (f:=[(2,1),(7,3),(316067,1)]) (.cons pr2 (.cons pr7 (.cons pr316067 .nil))) (by decide +kernel)
theorem pr234610919 : Nat.Prime 234610919 :=
  certified_prime (a:=7) (f:=[(2,1),(977,1),(120067,1)]) (.cons pr2 (.cons pr977 (.cons pr120067 .nil))) (by decide +kernel)
theorem pr236049571 : Nat.Prime 236049571 :=
  certified_prime (a:=22) (f:=[(2,1),(3,2),(5,1),(2622773,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr2622773 .nil)))) (by decide +kernel)
theorem pr236272469 : Nat.Prime 236272469 :=
  certified_prime (a:=2) (f:=[(2,2),(23,1),(839,1),(3061,1)]) (.cons pr2 (.cons pr23 (.cons pr839 (.cons pr3061 .nil)))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
