module
public import TrillionPrimes08
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr105323 : Nat.Prime 105323 :=
  certified_prime (a:=2) (f:=[(2,1),(7,1),(7523,1)]) (.cons pr2 (.cons pr7 (.cons pr7523 .nil))) (by decide +kernel)
theorem pr105733 : Nat.Prime 105733 :=
  certified_prime (a:=6) (f:=[(2,2),(3,3),(11,1),(89,1)]) (.cons pr2 (.cons pr3 (.cons pr11 (.cons pr89 .nil)))) (by decide +kernel)
theorem pr108131 : Nat.Prime 108131 :=
  certified_prime (a:=6) (f:=[(2,1),(5,1),(11,1),(983,1)]) (.cons pr2 (.cons pr5 (.cons pr11 (.cons pr983 .nil)))) (by decide +kernel)
theorem pr108677 : Nat.Prime 108677 :=
  certified_prime (a:=2) (f:=[(2,2),(101,1),(269,1)]) (.cons pr2 (.cons pr101 (.cons pr269 .nil))) (by decide +kernel)
theorem pr109199 : Nat.Prime 109199 :=
  certified_prime (a:=19) (f:=[(2,1),(71,1),(769,1)]) (.cons pr2 (.cons pr71 (.cons pr769 .nil))) (by decide +kernel)
theorem pr110879 : Nat.Prime 110879 :=
  certified_prime (a:=13) (f:=[(2,1),(55439,1)]) (.cons pr2 (.cons pr55439 .nil)) (by decide +kernel)
theorem pr114773 : Nat.Prime 114773 :=
  certified_prime (a:=2) (f:=[(2,2),(7,1),(4099,1)]) (.cons pr2 (.cons pr7 (.cons pr4099 .nil))) (by decide +kernel)
theorem pr117643 : Nat.Prime 117643 :=
  certified_prime (a:=2) (f:=[(2,1),(3,1),(7,1),(2801,1)]) (.cons pr2 (.cons pr3 (.cons pr7 (.cons pr2801 .nil)))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
