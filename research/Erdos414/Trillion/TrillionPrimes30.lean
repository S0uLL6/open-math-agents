module
public import TrillionPrimes29
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr3762821 : Nat.Prime 3762821 :=
  certified_prime (a:=2) (f:=[(2,2),(5,1),(47,1),(4003,1)]) (.cons pr2 (.cons pr5 (.cons pr47 (.cons pr4003 .nil)))) (by decide +kernel)
theorem pr4049533 : Nat.Prime 4049533 :=
  certified_prime (a:=2) (f:=[(2,2),(3,2),(197,1),(571,1)]) (.cons pr2 (.cons pr3 (.cons pr197 (.cons pr571 .nil)))) (by decide +kernel)
theorem pr4104587 : Nat.Prime 4104587 :=
  certified_prime (a:=2) (f:=[(2,1),(31,1),(239,1),(277,1)]) (.cons pr2 (.cons pr31 (.cons pr239 (.cons pr277 .nil)))) (by decide +kernel)
theorem pr4450003 : Nat.Prime 4450003 :=
  certified_prime (a:=14) (f:=[(2,1),(3,1),(741667,1)]) (.cons pr2 (.cons pr3 (.cons pr741667 .nil))) (by decide +kernel)
theorem pr4541351 : Nat.Prime 4541351 :=
  certified_prime (a:=11) (f:=[(2,1),(5,2),(11,1),(23,1),(359,1)]) (.cons pr2 (.cons pr5 (.cons pr11 (.cons pr23 (.cons pr359 .nil))))) (by decide +kernel)
theorem pr4604701 : Nat.Prime 4604701 :=
  certified_prime (a:=2) (f:=[(2,2),(3,1),(5,2),(15349,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr15349 .nil)))) (by decide +kernel)
theorem pr4633201 : Nat.Prime 4633201 :=
  certified_prime (a:=7) (f:=[(2,4),(3,4),(5,2),(11,1),(13,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr11 (.cons pr13 .nil))))) (by decide +kernel)
theorem pr5480627 : Nat.Prime 5480627 :=
  certified_prime (a:=5) (f:=[(2,1),(19,1),(233,1),(619,1)]) (.cons pr2 (.cons pr19 (.cons pr233 (.cons pr619 .nil)))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
