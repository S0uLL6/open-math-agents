module
public import TrillionPrimes44
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr248226731 : Nat.Prime 248226731 :=
  certified_prime (a:=2) (f:=[(2,1),(5,1),(211,1),(117643,1)]) (.cons pr2 (.cons pr5 (.cons pr211 (.cons pr117643 .nil)))) (by decide +kernel)
theorem pr259826111 : Nat.Prime 259826111 :=
  certified_prime (a:=19) (f:=[(2,1),(5,1),(25982611,1)]) (.cons pr2 (.cons pr5 (.cons pr25982611 .nil))) (by decide +kernel)
theorem pr259893581 : Nat.Prime 259893581 :=
  certified_prime (a:=3) (f:=[(2,2),(5,1),(12994679,1)]) (.cons pr2 (.cons pr5 (.cons pr12994679 .nil))) (by decide +kernel)
theorem pr266325221 : Nat.Prime 266325221 :=
  certified_prime (a:=2) (f:=[(2,2),(5,1),(7,1),(691,1),(2753,1)]) (.cons pr2 (.cons pr5 (.cons pr7 (.cons pr691 (.cons pr2753 .nil))))) (by decide +kernel)
theorem pr271086181 : Nat.Prime 271086181 :=
  certified_prime (a:=6) (f:=[(2,2),(3,1),(5,1),(233,1),(19391,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr233 (.cons pr19391 .nil))))) (by decide +kernel)
theorem pr285467821 : Nat.Prime 285467821 :=
  certified_prime (a:=14) (f:=[(2,2),(3,1),(5,1),(11,1),(432527,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr11 (.cons pr432527 .nil))))) (by decide +kernel)
theorem pr302006693 : Nat.Prime 302006693 :=
  certified_prime (a:=2) (f:=[(2,2),(13,1),(617,1),(9413,1)]) (.cons pr2 (.cons pr13 (.cons pr617 (.cons pr9413 .nil)))) (by decide +kernel)
theorem pr302920757 : Nat.Prime 302920757 :=
  certified_prime (a:=2) (f:=[(2,2),(17,1),(89,1),(50053,1)]) (.cons pr2 (.cons pr17 (.cons pr89 (.cons pr50053 .nil)))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
