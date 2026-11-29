module
public import TrillionPrimes07
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr100043 : Nat.Prime 100043 :=
  certified_prime (a:=2) (f:=[(2,1),(50021,1)]) (.cons pr2 (.cons pr50021 .nil)) (by decide +kernel)
theorem pr100517 : Nat.Prime 100517 :=
  certified_prime (a:=2) (f:=[(2,2),(13,1),(1933,1)]) (.cons pr2 (.cons pr13 (.cons pr1933 .nil))) (by decide +kernel)
theorem pr100699 : Nat.Prime 100699 :=
  certified_prime (a:=2) (f:=[(2,1),(3,1),(13,1),(1291,1)]) (.cons pr2 (.cons pr3 (.cons pr13 (.cons pr1291 .nil)))) (by decide +kernel)
theorem pr100823 : Nat.Prime 100823 :=
  certified_prime (a:=5) (f:=[(2,1),(50411,1)]) (.cons pr2 (.cons pr50411 .nil)) (by decide +kernel)
theorem pr101701 : Nat.Prime 101701 :=
  certified_prime (a:=2) (f:=[(2,2),(3,2),(5,2),(113,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr113 .nil)))) (by decide +kernel)
theorem pr102551 : Nat.Prime 102551 :=
  certified_prime (a:=13) (f:=[(2,1),(5,2),(7,1),(293,1)]) (.cons pr2 (.cons pr5 (.cons pr7 (.cons pr293 .nil)))) (by decide +kernel)
theorem pr102769 : Nat.Prime 102769 :=
  certified_prime (a:=11) (f:=[(2,4),(3,1),(2141,1)]) (.cons pr2 (.cons pr3 (.cons pr2141 .nil))) (by decide +kernel)
theorem pr103123 : Nat.Prime 103123 :=
  certified_prime (a:=3) (f:=[(2,1),(3,2),(17,1),(337,1)]) (.cons pr2 (.cons pr3 (.cons pr17 (.cons pr337 .nil)))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
