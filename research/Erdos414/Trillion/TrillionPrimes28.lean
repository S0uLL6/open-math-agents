module
public import TrillionPrimes27
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr2448647 : Nat.Prime 2448647 :=
  certified_prime (a:=5) (f:=[(2,1),(17,1),(72019,1)]) (.cons pr2 (.cons pr17 (.cons pr72019 .nil))) (by decide +kernel)
theorem pr2528651 : Nat.Prime 2528651 :=
  certified_prime (a:=2) (f:=[(2,1),(5,2),(103,1),(491,1)]) (.cons pr2 (.cons pr5 (.cons pr103 (.cons pr491 .nil)))) (by decide +kernel)
theorem pr2581933 : Nat.Prime 2581933 :=
  certified_prime (a:=2) (f:=[(2,2),(3,1),(215161,1)]) (.cons pr2 (.cons pr3 (.cons pr215161 .nil))) (by decide +kernel)
theorem pr2622773 : Nat.Prime 2622773 :=
  certified_prime (a:=2) (f:=[(2,2),(655693,1)]) (.cons pr2 (.cons pr655693 .nil)) (by decide +kernel)
theorem pr2739241 : Nat.Prime 2739241 :=
  certified_prime (a:=11) (f:=[(2,3),(3,2),(5,1),(7,1),(1087,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr7 (.cons pr1087 .nil))))) (by decide +kernel)
theorem pr2756009 : Nat.Prime 2756009 :=
  certified_prime (a:=3) (f:=[(2,3),(59,1),(5839,1)]) (.cons pr2 (.cons pr59 (.cons pr5839 .nil))) (by decide +kernel)
theorem pr2761987 : Nat.Prime 2761987 :=
  certified_prime (a:=2) (f:=[(2,1),(3,1),(349,1),(1319,1)]) (.cons pr2 (.cons pr3 (.cons pr349 (.cons pr1319 .nil)))) (by decide +kernel)
theorem pr2828339 : Nat.Prime 2828339 :=
  certified_prime (a:=2) (f:=[(2,1),(67,1),(21107,1)]) (.cons pr2 (.cons pr67 (.cons pr21107 .nil))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
