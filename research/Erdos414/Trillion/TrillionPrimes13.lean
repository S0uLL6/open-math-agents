module
public import TrillionPrimes12
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr189961 : Nat.Prime 189961 :=
  certified_prime (a:=13) (f:=[(2,3),(3,1),(5,1),(1583,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr1583 .nil)))) (by decide +kernel)
theorem pr192191 : Nat.Prime 192191 :=
  certified_prime (a:=17) (f:=[(2,1),(5,1),(19219,1)]) (.cons pr2 (.cons pr5 (.cons pr19219 .nil))) (by decide +kernel)
theorem pr194371 : Nat.Prime 194371 :=
  certified_prime (a:=2) (f:=[(2,1),(3,1),(5,1),(11,1),(19,1),(31,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr11 (.cons pr19 (.cons pr31 .nil)))))) (by decide +kernel)
theorem pr197233 : Nat.Prime 197233 :=
  certified_prime (a:=5) (f:=[(2,4),(3,1),(7,1),(587,1)]) (.cons pr2 (.cons pr3 (.cons pr7 (.cons pr587 .nil)))) (by decide +kernel)
theorem pr197893 : Nat.Prime 197893 :=
  certified_prime (a:=2) (f:=[(2,2),(3,2),(23,1),(239,1)]) (.cons pr2 (.cons pr3 (.cons pr23 (.cons pr239 .nil)))) (by decide +kernel)
theorem pr199399 : Nat.Prime 199399 :=
  certified_prime (a:=7) (f:=[(2,1),(3,1),(167,1),(199,1)]) (.cons pr2 (.cons pr3 (.cons pr167 (.cons pr199 .nil)))) (by decide +kernel)
theorem pr207331 : Nat.Prime 207331 :=
  certified_prime (a:=2) (f:=[(2,1),(3,1),(5,1),(6911,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr6911 .nil)))) (by decide +kernel)
theorem pr208073 : Nat.Prime 208073 :=
  certified_prime (a:=3) (f:=[(2,3),(31,1),(839,1)]) (.cons pr2 (.cons pr31 (.cons pr839 .nil))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
