module
public import TrillionPrimes57
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr62553136277 : Nat.Prime 62553136277 :=
  certified_prime (a:=2) (f:=[(2,2),(6679,1),(2341411,1)]) (.cons pr2 (.cons pr6679 (.cons pr2341411 .nil))) (by decide +kernel)
theorem pr62553136339 : Nat.Prime 62553136339 :=
  certified_prime (a:=7) (f:=[(2,1),(3,2),(7,1),(11,1),(449,1),(100517,1)]) (.cons pr2 (.cons pr3 (.cons pr7 (.cons pr11 (.cons pr449 (.cons pr100517 .nil)))))) (by decide +kernel)
theorem pr71489298631 : Nat.Prime 71489298631 :=
  certified_prime (a:=6) (f:=[(2,1),(3,1),(5,1),(41,1),(71,1),(479,1),(1709,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr41 (.cons pr71 (.cons pr479 (.cons pr1709 .nil))))))) (by decide +kernel)
theorem pr83404181681 : Nat.Prime 83404181681 :=
  certified_prime (a:=3) (f:=[(2,4),(5,1),(127,1),(269,1),(30517,1)]) (.cons pr2 (.cons pr5 (.cons pr127 (.cons pr269 (.cons pr30517 .nil))))) (by decide +kernel)
theorem pr83404181683 : Nat.Prime 83404181683 :=
  certified_prime (a:=2) (f:=[(2,1),(3,3),(59,1),(157,1),(166741,1)]) (.cons pr2 (.cons pr3 (.cons pr59 (.cons pr157 (.cons pr166741 .nil))))) (by decide +kernel)
theorem pr83404181689 : Nat.Prime 83404181689 :=
  certified_prime (a:=7) (f:=[(2,3),(3,1),(9227,1),(376631,1)]) (.cons pr2 (.cons pr3 (.cons pr9227 (.cons pr376631 .nil)))) (by decide +kernel)
theorem pr83404181753 : Nat.Prime 83404181753 :=
  certified_prime (a:=3) (f:=[(2,3),(113,1),(92261263,1)]) (.cons pr2 (.cons pr113 (.cons pr92261263 .nil))) (by decide +kernel)
theorem pr100085018021 : Nat.Prime 100085018021 :=
  certified_prime (a:=2) (f:=[(2,2),(5,1),(13,1),(223,1),(1726199,1)]) (.cons pr2 (.cons pr5 (.cons pr13 (.cons pr223 (.cons pr1726199 .nil))))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
