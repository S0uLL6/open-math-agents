module
public import TrillionPrimes25
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr1849843 : Nat.Prime 1849843 :=
  certified_prime (a:=7) (f:=[(2,1),(3,2),(102769,1)]) (.cons pr2 (.cons pr3 (.cons pr102769 .nil))) (by decide +kernel)
theorem pr1881071 : Nat.Prime 1881071 :=
  certified_prime (a:=22) (f:=[(2,1),(5,1),(188107,1)]) (.cons pr2 (.cons pr5 (.cons pr188107 .nil))) (by decide +kernel)
theorem pr1986823 : Nat.Prime 1986823 :=
  certified_prime (a:=3) (f:=[(2,1),(3,3),(36793,1)]) (.cons pr2 (.cons pr3 (.cons pr36793 .nil))) (by decide +kernel)
theorem pr1997111 : Nat.Prime 1997111 :=
  certified_prime (a:=7) (f:=[(2,1),(5,1),(41,1),(4871,1)]) (.cons pr2 (.cons pr5 (.cons pr41 (.cons pr4871 .nil)))) (by decide +kernel)
theorem pr2005547 : Nat.Prime 2005547 :=
  certified_prime (a:=2) (f:=[(2,1),(1002773,1)]) (.cons pr2 (.cons pr1002773 .nil)) (by decide +kernel)
theorem pr2010571 : Nat.Prime 2010571 :=
  certified_prime (a:=2) (f:=[(2,1),(3,1),(5,1),(29,1),(2311,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr29 (.cons pr2311 .nil))))) (by decide +kernel)
theorem pr2031251 : Nat.Prime 2031251 :=
  certified_prime (a:=10) (f:=[(2,1),(5,7),(13,1)]) (.cons pr2 (.cons pr5 (.cons pr13 .nil))) (by decide +kernel)
theorem pr2054189 : Nat.Prime 2054189 :=
  certified_prime (a:=2) (f:=[(2,2),(157,1),(3271,1)]) (.cons pr2 (.cons pr157 (.cons pr3271 .nil))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
