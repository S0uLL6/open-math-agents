module
public import TrillionPrimes59
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr142978597199 : Nat.Prime 142978597199 :=
  certified_prime (a:=7) (f:=[(2,1),(1049,1),(7691,1),(8861,1)]) (.cons pr2 (.cons pr1049 (.cons pr7691 (.cons pr8861 .nil)))) (by decide +kernel)
theorem pr166808363387 : Nat.Prime 166808363387 :=
  certified_prime (a:=2) (f:=[(2,1),(7,2),(89,1),(19125013,1)]) (.cons pr2 (.cons pr7 (.cons pr89 (.cons pr19125013 .nil)))) (by decide +kernel)
theorem pr166808363401 : Nat.Prime 166808363401 :=
  certified_prime (a:=17) (f:=[(2,3),(3,2),(5,2),(7,1),(397,1),(33347,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr7 (.cons pr397 (.cons pr33347 .nil)))))) (by decide +kernel)
theorem pr166808363411 : Nat.Prime 166808363411 :=
  certified_prime (a:=2) (f:=[(2,1),(5,1),(13,1),(1283141257,1)]) (.cons pr2 (.cons pr5 (.cons pr13 (.cons pr1283141257 .nil)))) (by decide +kernel)
theorem pr166808363413 : Nat.Prime 166808363413 :=
  certified_prime (a:=11) (f:=[(2,2),(3,1),(19,1),(2039,1),(358811,1)]) (.cons pr2 (.cons pr3 (.cons pr19 (.cons pr2039 (.cons pr358811 .nil))))) (by decide +kernel)
theorem pr166808363417 : Nat.Prime 166808363417 :=
  certified_prime (a:=3) (f:=[(2,3),(9209,1),(2264203,1)]) (.cons pr2 (.cons pr9209 (.cons pr2264203 .nil))) (by decide +kernel)
theorem pr166808363453 : Nat.Prime 166808363453 :=
  certified_prime (a:=2) (f:=[(2,2),(47,1),(887278529,1)]) (.cons pr2 (.cons pr47 (.cons pr887278529 .nil))) (by decide +kernel)
theorem pr166808363471 : Nat.Prime 166808363471 :=
  certified_prime (a:=14) (f:=[(2,1),(5,1),(7,1),(41,1),(71,1),(479,1),(1709,1)]) (.cons pr2 (.cons pr5 (.cons pr7 (.cons pr41 (.cons pr71 (.cons pr479 (.cons pr1709 .nil))))))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
