module
public import TrillionPrimes61
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr333616726873 : Nat.Prime 333616726873 :=
  certified_prime (a:=5) (f:=[(2,3),(3,2),(11,2),(13,1),(53,1),(55579,1)]) (.cons pr2 (.cons pr3 (.cons pr11 (.cons pr13 (.cons pr53 (.cons pr55579 .nil)))))) (by decide +kernel)
theorem pr500425090159 : Nat.Prime 500425090159 :=
  certified_prime (a:=7) (f:=[(2,1),(3,1),(7,2),(89,1),(19125013,1)]) (.cons pr2 (.cons pr3 (.cons pr7 (.cons pr89 (.cons pr19125013 .nil))))) (by decide +kernel)
theorem pr500425090171 : Nat.Prime 500425090171 :=
  certified_prime (a:=10) (f:=[(2,1),(3,1),(5,1),(17,1),(981225667,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr17 (.cons pr981225667 .nil))))) (by decide +kernel)
theorem pr500425090189 : Nat.Prime 500425090189 :=
  certified_prime (a:=6) (f:=[(2,2),(3,1),(41702090849,1)]) (.cons pr2 (.cons pr3 (.cons pr41702090849 .nil))) (by decide +kernel)
theorem pr500425090219 : Nat.Prime 500425090219 :=
  certified_prime (a:=3) (f:=[(2,1),(3,2),(27801393901,1)]) (.cons pr2 (.cons pr3 (.cons pr27801393901 .nil))) (by decide +kernel)
theorem pr500425090367 : Nat.Prime 500425090367 :=
  certified_prime (a:=5) (f:=[(2,1),(61,1),(293,1),(13999471,1)]) (.cons pr2 (.cons pr61 (.cons pr293 (.cons pr13999471 .nil)))) (by decide +kernel)
theorem pr500425090801 : Nat.Prime 500425090801 :=
  certified_prime (a:=14) (f:=[(2,4),(3,1),(5,2),(59,1),(1213,1),(5827,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr59 (.cons pr1213 (.cons pr5827 .nil)))))) (by decide +kernel)
theorem pr500425090849 : Nat.Prime 500425090849 :=
  certified_prime (a:=7) (f:=[(2,5),(3,3),(239,1),(2423413,1)]) (.cons pr2 (.cons pr3 (.cons pr239 (.cons pr2423413 .nil)))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
