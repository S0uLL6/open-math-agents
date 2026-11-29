module
public import TrillionPrimes35
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr22143193 : Nat.Prime 22143193 :=
  certified_prime (a:=5) (f:=[(2,3),(3,1),(131,1),(7043,1)]) (.cons pr2 (.cons pr3 (.cons pr131 (.cons pr7043 .nil)))) (by decide +kernel)
theorem pr22885991 : Nat.Prime 22885991 :=
  certified_prime (a:=7) (f:=[(2,1),(5,1),(853,1),(2683,1)]) (.cons pr2 (.cons pr5 (.cons pr853 (.cons pr2683 .nil)))) (by decide +kernel)
theorem pr23307023 : Nat.Prime 23307023 :=
  certified_prime (a:=5) (f:=[(2,1),(67,1),(173933,1)]) (.cons pr2 (.cons pr67 (.cons pr173933 .nil))) (by decide +kernel)
theorem pr24857197 : Nat.Prime 24857197 :=
  certified_prime (a:=6) (f:=[(2,2),(3,1),(7,1),(13,2),(17,1),(103,1)]) (.cons pr2 (.cons pr3 (.cons pr7 (.cons pr13 (.cons pr17 (.cons pr103 .nil)))))) (by decide +kernel)
theorem pr25184323 : Nat.Prime 25184323 :=
  certified_prime (a:=2) (f:=[(2,1),(3,2),(1399129,1)]) (.cons pr2 (.cons pr3 (.cons pr1399129 .nil))) (by decide +kernel)
theorem pr25982611 : Nat.Prime 25982611 :=
  certified_prime (a:=2) (f:=[(2,1),(3,1),(5,1),(866087,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr866087 .nil)))) (by decide +kernel)
theorem pr26478919 : Nat.Prime 26478919 :=
  certified_prime (a:=3) (f:=[(2,1),(3,2),(461,1),(3191,1)]) (.cons pr2 (.cons pr3 (.cons pr461 (.cons pr3191 .nil)))) (by decide +kernel)
theorem pr26828129 : Nat.Prime 26828129 :=
  certified_prime (a:=3) (f:=[(2,5),(838379,1)]) (.cons pr2 (.cons pr838379 .nil)) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
