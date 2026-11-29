module
public import TrillionPrimes31
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr6628981 : Nat.Prime 6628981 :=
  certified_prime (a:=6) (f:=[(2,2),(3,1),(5,1),(17,1),(67,1),(97,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr17 (.cons pr67 (.cons pr97 .nil)))))) (by decide +kernel)
theorem pr6653483 : Nat.Prime 6653483 :=
  certified_prime (a:=2) (f:=[(2,1),(11,1),(193,1),(1567,1)]) (.cons pr2 (.cons pr11 (.cons pr193 (.cons pr1567 .nil)))) (by decide +kernel)
theorem pr6784597 : Nat.Prime 6784597 :=
  certified_prime (a:=5) (f:=[(2,2),(3,2),(7,1),(13,1),(19,1),(109,1)]) (.cons pr2 (.cons pr3 (.cons pr7 (.cons pr13 (.cons pr19 (.cons pr109 .nil)))))) (by decide +kernel)
theorem pr7344503 : Nat.Prime 7344503 :=
  certified_prime (a:=5) (f:=[(2,1),(11,1),(47,1),(7103,1)]) (.cons pr2 (.cons pr11 (.cons pr47 (.cons pr7103 .nil)))) (by decide +kernel)
theorem pr7647667 : Nat.Prime 7647667 :=
  certified_prime (a:=2) (f:=[(2,1),(3,1),(13,1),(98047,1)]) (.cons pr2 (.cons pr3 (.cons pr13 (.cons pr98047 .nil)))) (by decide +kernel)
theorem pr7772507 : Nat.Prime 7772507 :=
  certified_prime (a:=2) (f:=[(2,1),(7,1),(31,1),(17909,1)]) (.cons pr2 (.cons pr7 (.cons pr31 (.cons pr17909 .nil)))) (by decide +kernel)
theorem pr8296447 : Nat.Prime 8296447 :=
  certified_prime (a:=5) (f:=[(2,1),(3,1),(137,1),(10093,1)]) (.cons pr2 (.cons pr3 (.cons pr137 (.cons pr10093 .nil)))) (by decide +kernel)
theorem pr8454269 : Nat.Prime 8454269 :=
  certified_prime (a:=2) (f:=[(2,2),(2113567,1)]) (.cons pr2 (.cons pr2113567 .nil)) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
