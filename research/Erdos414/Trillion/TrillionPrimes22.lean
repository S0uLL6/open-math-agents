module
public import TrillionPrimes21
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr799313 : Nat.Prime 799313 :=
  certified_prime (a:=3) (f:=[(2,4),(49957,1)]) (.cons pr2 (.cons pr49957 .nil)) (by decide +kernel)
theorem pr806929 : Nat.Prime 806929 :=
  certified_prime (a:=13) (f:=[(2,4),(3,1),(16811,1)]) (.cons pr2 (.cons pr3 (.cons pr16811 .nil))) (by decide +kernel)
theorem pr838379 : Nat.Prime 838379 :=
  certified_prime (a:=2) (f:=[(2,1),(419189,1)]) (.cons pr2 (.cons pr419189 .nil)) (by decide +kernel)
theorem pr866087 : Nat.Prime 866087 :=
  certified_prime (a:=5) (f:=[(2,1),(13,1),(33311,1)]) (.cons pr2 (.cons pr13 (.cons pr33311 .nil))) (by decide +kernel)
theorem pr871517 : Nat.Prime 871517 :=
  certified_prime (a:=2) (f:=[(2,2),(23,1),(9473,1)]) (.cons pr2 (.cons pr23 (.cons pr9473 .nil))) (by decide +kernel)
theorem pr885821 : Nat.Prime 885821 :=
  certified_prime (a:=3) (f:=[(2,2),(5,1),(13,1),(3407,1)]) (.cons pr2 (.cons pr5 (.cons pr13 (.cons pr3407 .nil)))) (by decide +kernel)
theorem pr903641 : Nat.Prime 903641 :=
  certified_prime (a:=6) (f:=[(2,3),(5,1),(19,1),(29,1),(41,1)]) (.cons pr2 (.cons pr5 (.cons pr19 (.cons pr29 (.cons pr41 .nil))))) (by decide +kernel)
theorem pr950023 : Nat.Prime 950023 :=
  certified_prime (a:=6) (f:=[(2,1),(3,3),(73,1),(241,1)]) (.cons pr2 (.cons pr3 (.cons pr73 (.cons pr241 .nil)))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
