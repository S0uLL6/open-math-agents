module
public import TrillionPrimes19
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr569137 : Nat.Prime 569137 :=
  certified_prime (a:=5) (f:=[(2,4),(3,1),(71,1),(167,1)]) (.cons pr2 (.cons pr3 (.cons pr71 (.cons pr167 .nil)))) (by decide +kernel)
theorem pr587989 : Nat.Prime 587989 :=
  certified_prime (a:=2) (f:=[(2,2),(3,2),(16333,1)]) (.cons pr2 (.cons pr3 (.cons pr16333 .nil))) (by decide +kernel)
theorem pr598151 : Nat.Prime 598151 :=
  certified_prime (a:=11) (f:=[(2,1),(5,2),(7,1),(1709,1)]) (.cons pr2 (.cons pr5 (.cons pr7 (.cons pr1709 .nil)))) (by decide +kernel)
theorem pr619589 : Nat.Prime 619589 :=
  certified_prime (a:=2) (f:=[(2,2),(154897,1)]) (.cons pr2 (.cons pr154897 .nil)) (by decide +kernel)
theorem pr634307 : Nat.Prime 634307 :=
  certified_prime (a:=2) (f:=[(2,1),(239,1),(1327,1)]) (.cons pr2 (.cons pr239 (.cons pr1327 .nil))) (by decide +kernel)
theorem pr639713 : Nat.Prime 639713 :=
  certified_prime (a:=3) (f:=[(2,5),(19991,1)]) (.cons pr2 (.cons pr19991 .nil)) (by decide +kernel)
theorem pr645019 : Nat.Prime 645019 :=
  certified_prime (a:=2) (f:=[(2,1),(3,1),(11,1),(29,1),(337,1)]) (.cons pr2 (.cons pr3 (.cons pr11 (.cons pr29 (.cons pr337 .nil))))) (by decide +kernel)
theorem pr645941 : Nat.Prime 645941 :=
  certified_prime (a:=2) (f:=[(2,2),(5,1),(32297,1)]) (.cons pr2 (.cons pr5 (.cons pr32297 .nil))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
