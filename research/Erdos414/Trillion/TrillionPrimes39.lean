module
public import TrillionPrimes38
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr54512537 : Nat.Prime 54512537 :=
  certified_prime (a:=3) (f:=[(2,3),(13,1),(263,1),(1993,1)]) (.cons pr2 (.cons pr13 (.cons pr263 (.cons pr1993 .nil)))) (by decide +kernel)
theorem pr56271797 : Nat.Prime 56271797 :=
  certified_prime (a:=2) (f:=[(2,2),(7,2),(53,1),(5417,1)]) (.cons pr2 (.cons pr7 (.cons pr53 (.cons pr5417 .nil)))) (by decide +kernel)
theorem pr56609173 : Nat.Prime 56609173 :=
  certified_prime (a:=2) (f:=[(2,2),(3,3),(263,1),(1993,1)]) (.cons pr2 (.cons pr3 (.cons pr263 (.cons pr1993 .nil)))) (by decide +kernel)
theorem pr57632741 : Nat.Prime 57632741 :=
  certified_prime (a:=2) (f:=[(2,2),(5,1),(11,1),(241,1),(1087,1)]) (.cons pr2 (.cons pr5 (.cons pr11 (.cons pr241 (.cons pr1087 .nil))))) (by decide +kernel)
theorem pr60078647 : Nat.Prime 60078647 :=
  certified_prime (a:=5) (f:=[(2,1),(17,1),(19,1),(93001,1)]) (.cons pr2 (.cons pr17 (.cons pr19 (.cons pr93001 .nil)))) (by decide +kernel)
theorem pr62377699 : Nat.Prime 62377699 :=
  certified_prime (a:=10) (f:=[(2,1),(3,1),(10396283,1)]) (.cons pr2 (.cons pr3 (.cons pr10396283 .nil))) (by decide +kernel)
theorem pr64009349 : Nat.Prime 64009349 :=
  certified_prime (a:=2) (f:=[(2,2),(13,1),(1230949,1)]) (.cons pr2 (.cons pr13 (.cons pr1230949 .nil))) (by decide +kernel)
theorem pr66484003 : Nat.Prime 66484003 :=
  certified_prime (a:=2) (f:=[(2,1),(3,1),(13,1),(19,1),(113,1),(397,1)]) (.cons pr2 (.cons pr3 (.cons pr13 (.cons pr19 (.cons pr113 (.cons pr397 .nil)))))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
