module
public import TrillionPrimes55
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr27801393901 : Nat.Prime 27801393901 :=
  certified_prime (a:=10) (f:=[(2,2),(3,1),(5,2),(7,1),(397,1),(33347,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr7 (.cons pr397 (.cons pr33347 .nil)))))) (by decide +kernel)
theorem pr28595719441 : Nat.Prime 28595719441 :=
  certified_prime (a:=23) (f:=[(2,4),(3,3),(5,1),(397,1),(33347,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr397 (.cons pr33347 .nil))))) (by decide +kernel)
theorem pr29436770029 : Nat.Prime 29436770029 :=
  certified_prime (a:=2) (f:=[(2,2),(3,1),(167,1),(14689007,1)]) (.cons pr2 (.cons pr3 (.cons pr167 (.cons pr14689007 .nil)))) (by decide +kernel)
theorem pr31276568137 : Nat.Prime 31276568137 :=
  certified_prime (a:=5) (f:=[(2,3),(3,1),(11,1),(118471849,1)]) (.cons pr2 (.cons pr3 (.cons pr11 (.cons pr118471849 .nil)))) (by decide +kernel)
theorem pr33361672699 : Nat.Prime 33361672699 :=
  certified_prime (a:=3) (f:=[(2,1),(3,2),(1853426261,1)]) (.cons pr2 (.cons pr3 (.cons pr1853426261 .nil))) (by decide +kernel)
theorem pr35744649299 : Nat.Prime 35744649299 :=
  certified_prime (a:=2) (f:=[(2,1),(1193,1),(14980993,1)]) (.cons pr2 (.cons pr1193 (.cons pr14980993 .nil))) (by decide +kernel)
theorem pr41702090831 : Nat.Prime 41702090831 :=
  certified_prime (a:=7) (f:=[(2,1),(5,1),(26951,1),(154733,1)]) (.cons pr2 (.cons pr5 (.cons pr26951 (.cons pr154733 .nil)))) (by decide +kernel)
theorem pr41702090849 : Nat.Prime 41702090849 :=
  certified_prime (a:=3) (f:=[(2,5),(11,1),(118471849,1)]) (.cons pr2 (.cons pr11 (.cons pr118471849 .nil))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
