module
public import TrillionPrimes32
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr8477327 : Nat.Prime 8477327 :=
  certified_prime (a:=5) (f:=[(2,1),(11,1),(13,1),(29641,1)]) (.cons pr2 (.cons pr11 (.cons pr13 (.cons pr29641 .nil)))) (by decide +kernel)
theorem pr8735861 : Nat.Prime 8735861 :=
  certified_prime (a:=3) (f:=[(2,2),(5,1),(7,1),(23,1),(2713,1)]) (.cons pr2 (.cons pr5 (.cons pr7 (.cons pr23 (.cons pr2713 .nil))))) (by decide +kernel)
theorem pr9588157 : Nat.Prime 9588157 :=
  certified_prime (a:=2) (f:=[(2,2),(3,1),(257,1),(3109,1)]) (.cons pr2 (.cons pr3 (.cons pr257 (.cons pr3109 .nil)))) (by decide +kernel)
theorem pr9796889 : Nat.Prime 9796889 :=
  certified_prime (a:=3) (f:=[(2,3),(167,1),(7333,1)]) (.cons pr2 (.cons pr167 (.cons pr7333 .nil))) (by decide +kernel)
theorem pr10396283 : Nat.Prime 10396283 :=
  certified_prime (a:=2) (f:=[(2,1),(13,1),(17,1),(43,1),(547,1)]) (.cons pr2 (.cons pr13 (.cons pr17 (.cons pr43 (.cons pr547 .nil))))) (by decide +kernel)
theorem pr10936819 : Nat.Prime 10936819 :=
  certified_prime (a:=11) (f:=[(2,1),(3,2),(19,1),(113,1),(283,1)]) (.cons pr2 (.cons pr3 (.cons pr19 (.cons pr113 (.cons pr283 .nil))))) (by decide +kernel)
theorem pr12770507 : Nat.Prime 12770507 :=
  certified_prime (a:=2) (f:=[(2,1),(7,1),(269,1),(3391,1)]) (.cons pr2 (.cons pr7 (.cons pr269 (.cons pr3391 .nil)))) (by decide +kernel)
theorem pr12994679 : Nat.Prime 12994679 :=
  certified_prime (a:=11) (f:=[(2,1),(23,1),(282493,1)]) (.cons pr2 (.cons pr23 (.cons pr282493 .nil))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
