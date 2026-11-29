module
public import TrillionPrimes50
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr2780139389 : Nat.Prime 2780139389 :=
  certified_prime (a:=2) (f:=[(2,2),(13,1),(5501,1),(9719,1)]) (.cons pr2 (.cons pr13 (.cons pr5501 (.cons pr9719 .nil)))) (by decide +kernel)
theorem pr3070092581 : Nat.Prime 3070092581 :=
  certified_prime (a:=2) (f:=[(2,2),(5,1),(19,1),(2309,1),(3499,1)]) (.cons pr2 (.cons pr5 (.cons pr19 (.cons pr2309 (.cons pr3499 .nil))))) (by decide +kernel)
theorem pr3207853141 : Nat.Prime 3207853141 :=
  certified_prime (a:=2) (f:=[(2,2),(3,1),(5,1),(5501,1),(9719,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr5501 (.cons pr9719 .nil))))) (by decide +kernel)
theorem pr3218167783 : Nat.Prime 3218167783 :=
  certified_prime (a:=5) (f:=[(2,1),(3,2),(178787099,1)]) (.cons pr2 (.cons pr3 (.cons pr178787099 .nil))) (by decide +kernel)
theorem pr3336167267 : Nat.Prime 3336167267 :=
  certified_prime (a:=2) (f:=[(2,1),(2477,1),(673429,1)]) (.cons pr2 (.cons pr2477 (.cons pr673429 .nil))) (by decide +kernel)
theorem pr3463149413 : Nat.Prime 3463149413 :=
  certified_prime (a:=2) (f:=[(2,2),(9221,1),(93893,1)]) (.cons pr2 (.cons pr9221 (.cons pr93893 .nil))) (by decide +kernel)
theorem pr3511755019 : Nat.Prime 3511755019 :=
  certified_prime (a:=2) (f:=[(2,1),(3,2),(67,1),(2911903,1)]) (.cons pr2 (.cons pr3 (.cons pr67 (.cons pr2911903 .nil)))) (by decide +kernel)
theorem pr4591055879 : Nat.Prime 4591055879 :=
  certified_prime (a:=7) (f:=[(2,1),(8849,1),(259411,1)]) (.cons pr2 (.cons pr8849 (.cons pr259411 .nil))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
