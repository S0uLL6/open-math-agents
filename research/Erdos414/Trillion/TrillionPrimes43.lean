module
public import TrillionPrimes42
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr149269229 : Nat.Prime 149269229 :=
  certified_prime (a:=2) (f:=[(2,2),(37317307,1)]) (.cons pr2 (.cons pr37317307 .nil)) (by decide +kernel)
theorem pr150912271 : Nat.Prime 150912271 :=
  certified_prime (a:=6) (f:=[(2,1),(3,2),(5,1),(37,1),(45319,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr37 (.cons pr45319 .nil))))) (by decide +kernel)
theorem pr168578437 : Nat.Prime 168578437 :=
  certified_prime (a:=2) (f:=[(2,2),(3,1),(13,1),(157,1),(6883,1)]) (.cons pr2 (.cons pr3 (.cons pr13 (.cons pr157 (.cons pr6883 .nil))))) (by decide +kernel)
theorem pr172085657 : Nat.Prime 172085657 :=
  certified_prime (a:=3) (f:=[(2,3),(43,1),(500249,1)]) (.cons pr2 (.cons pr43 (.cons pr500249 .nil))) (by decide +kernel)
theorem pr178787099 : Nat.Prime 178787099 :=
  certified_prime (a:=2) (f:=[(2,1),(7,1),(12770507,1)]) (.cons pr2 (.cons pr7 (.cons pr12770507 .nil))) (by decide +kernel)
theorem pr186900127 : Nat.Prime 186900127 :=
  certified_prime (a:=5) (f:=[(2,1),(3,1),(7,1),(4450003,1)]) (.cons pr2 (.cons pr3 (.cons pr7 (.cons pr4450003 .nil)))) (by decide +kernel)
theorem pr188413061 : Nat.Prime 188413061 :=
  certified_prime (a:=10) (f:=[(2,2),(5,1),(11,1),(859,1),(997,1)]) (.cons pr2 (.cons pr5 (.cons pr11 (.cons pr859 (.cons pr997 .nil))))) (by decide +kernel)
theorem pr197640241 : Nat.Prime 197640241 :=
  certified_prime (a:=11) (f:=[(2,4),(3,1),(5,1),(7,1),(117643,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr7 (.cons pr117643 .nil))))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
