module
public import TrillionPrimes33
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr13318033 : Nat.Prime 13318033 :=
  certified_prime (a:=5) (f:=[(2,4),(3,1),(7,1),(13,1),(3049,1)]) (.cons pr2 (.cons pr3 (.cons pr7 (.cons pr13 (.cons pr3049 .nil))))) (by decide +kernel)
theorem pr13637419 : Nat.Prime 13637419 :=
  certified_prime (a:=3) (f:=[(2,1),(3,1),(2272903,1)]) (.cons pr2 (.cons pr3 (.cons pr2272903 .nil))) (by decide +kernel)
theorem pr13904173 : Nat.Prime 13904173 :=
  certified_prime (a:=2) (f:=[(2,2),(3,2),(386227,1)]) (.cons pr2 (.cons pr3 (.cons pr386227 .nil))) (by decide +kernel)
theorem pr13999471 : Nat.Prime 13999471 :=
  certified_prime (a:=3) (f:=[(2,1),(3,1),(5,1),(466649,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr466649 .nil)))) (by decide +kernel)
theorem pr14689007 : Nat.Prime 14689007 :=
  certified_prime (a:=5) (f:=[(2,1),(7344503,1)]) (.cons pr2 (.cons pr7344503 .nil)) (by decide +kernel)
theorem pr14930263 : Nat.Prime 14930263 :=
  certified_prime (a:=3) (f:=[(2,1),(3,2),(103,1),(8053,1)]) (.cons pr2 (.cons pr3 (.cons pr103 (.cons pr8053 .nil)))) (by decide +kernel)
theorem pr14980993 : Nat.Prime 14980993 :=
  certified_prime (a:=5) (f:=[(2,7),(3,1),(13,1),(3001,1)]) (.cons pr2 (.cons pr3 (.cons pr13 (.cons pr3001 .nil)))) (by decide +kernel)
theorem pr15376877 : Nat.Prime 15376877 :=
  certified_prime (a:=2) (f:=[(2,2),(79,1),(48661,1)]) (.cons pr2 (.cons pr79 (.cons pr48661 .nil))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
