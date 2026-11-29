module
public import TrillionPrimes26
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr2071073 : Nat.Prime 2071073 :=
  certified_prime (a:=3) (f:=[(2,5),(61,1),(1061,1)]) (.cons pr2 (.cons pr61 (.cons pr1061 .nil))) (by decide +kernel)
theorem pr2113567 : Nat.Prime 2113567 :=
  certified_prime (a:=3) (f:=[(2,1),(3,1),(7,3),(13,1),(79,1)]) (.cons pr2 (.cons pr3 (.cons pr7 (.cons pr13 (.cons pr79 .nil))))) (by decide +kernel)
theorem pr2237957 : Nat.Prime 2237957 :=
  certified_prime (a:=2) (f:=[(2,2),(7,1),(257,1),(311,1)]) (.cons pr2 (.cons pr7 (.cons pr257 (.cons pr311 .nil)))) (by decide +kernel)
theorem pr2264203 : Nat.Prime 2264203 :=
  certified_prime (a:=5) (f:=[(2,1),(3,2),(125789,1)]) (.cons pr2 (.cons pr3 (.cons pr125789 .nil))) (by decide +kernel)
theorem pr2272903 : Nat.Prime 2272903 :=
  certified_prime (a:=17) (f:=[(2,1),(3,1),(378817,1)]) (.cons pr2 (.cons pr3 (.cons pr378817 .nil))) (by decide +kernel)
theorem pr2341411 : Nat.Prime 2341411 :=
  certified_prime (a:=2) (f:=[(2,1),(3,1),(5,1),(17,1),(4591,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr17 (.cons pr4591 .nil))))) (by decide +kernel)
theorem pr2409829 : Nat.Prime 2409829 :=
  certified_prime (a:=6) (f:=[(2,2),(3,1),(409,1),(491,1)]) (.cons pr2 (.cons pr3 (.cons pr409 (.cons pr491 .nil)))) (by decide +kernel)
theorem pr2423413 : Nat.Prime 2423413 :=
  certified_prime (a:=6) (f:=[(2,2),(3,3),(19,1),(1181,1)]) (.cons pr2 (.cons pr3 (.cons pr19 (.cons pr1181 .nil)))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
