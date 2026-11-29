module
public import TrillionPrimes30
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr5765731 : Nat.Prime 5765731 :=
  certified_prime (a:=3) (f:=[(2,1),(3,1),(5,1),(192191,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr192191 .nil)))) (by decide +kernel)
theorem pr6049151 : Nat.Prime 6049151 :=
  certified_prime (a:=11) (f:=[(2,1),(5,2),(337,1),(359,1)]) (.cons pr2 (.cons pr5 (.cons pr337 (.cons pr359 .nil)))) (by decide +kernel)
theorem pr6117367 : Nat.Prime 6117367 :=
  certified_prime (a:=11) (f:=[(2,1),(3,1),(53,1),(19237,1)]) (.cons pr2 (.cons pr3 (.cons pr53 (.cons pr19237 .nil)))) (by decide +kernel)
theorem pr6445247 : Nat.Prime 6445247 :=
  certified_prime (a:=5) (f:=[(2,1),(233,1),(13831,1)]) (.cons pr2 (.cons pr233 (.cons pr13831 .nil))) (by decide +kernel)
theorem pr6468031 : Nat.Prime 6468031 :=
  certified_prime (a:=21) (f:=[(2,1),(3,2),(5,1),(71867,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr71867 .nil)))) (by decide +kernel)
theorem pr6500209 : Nat.Prime 6500209 :=
  certified_prime (a:=43) (f:=[(2,4),(3,1),(11,1),(13,1),(947,1)]) (.cons pr2 (.cons pr3 (.cons pr11 (.cons pr13 (.cons pr947 .nil))))) (by decide +kernel)
theorem pr6500969 : Nat.Prime 6500969 :=
  certified_prime (a:=3) (f:=[(2,3),(389,1),(2089,1)]) (.cons pr2 (.cons pr389 (.cons pr2089 .nil))) (by decide +kernel)
theorem pr6517649 : Nat.Prime 6517649 :=
  certified_prime (a:=6) (f:=[(2,4),(23,1),(89,1),(199,1)]) (.cons pr2 (.cons pr23 (.cons pr89 (.cons pr199 .nil)))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
