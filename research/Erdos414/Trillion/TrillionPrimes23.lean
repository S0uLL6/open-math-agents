module
public import TrillionPrimes22
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr997267 : Nat.Prime 997267 :=
  certified_prime (a:=2) (f:=[(2,1),(3,1),(71,1),(2341,1)]) (.cons pr2 (.cons pr3 (.cons pr71 (.cons pr2341 .nil)))) (by decide +kernel)
theorem pr1000409 : Nat.Prime 1000409 :=
  certified_prime (a:=3) (f:=[(2,3),(23,1),(5437,1)]) (.cons pr2 (.cons pr23 (.cons pr5437 .nil))) (by decide +kernel)
theorem pr1002773 : Nat.Prime 1002773 :=
  certified_prime (a:=2) (f:=[(2,2),(250693,1)]) (.cons pr2 (.cons pr250693 .nil)) (by decide +kernel)
theorem pr1063709 : Nat.Prime 1063709 :=
  certified_prime (a:=2) (f:=[(2,2),(431,1),(617,1)]) (.cons pr2 (.cons pr431 (.cons pr617 .nil))) (by decide +kernel)
theorem pr1153109 : Nat.Prime 1153109 :=
  certified_prime (a:=2) (f:=[(2,2),(11,1),(73,1),(359,1)]) (.cons pr2 (.cons pr11 (.cons pr73 (.cons pr359 .nil)))) (by decide +kernel)
theorem pr1166227 : Nat.Prime 1166227 :=
  certified_prime (a:=2) (f:=[(2,1),(3,1),(194371,1)]) (.cons pr2 (.cons pr3 (.cons pr194371 .nil))) (by decide +kernel)
theorem pr1187051 : Nat.Prime 1187051 :=
  certified_prime (a:=2) (f:=[(2,1),(5,2),(23741,1)]) (.cons pr2 (.cons pr5 (.cons pr23741 .nil))) (by decide +kernel)
theorem pr1209877 : Nat.Prime 1209877 :=
  certified_prime (a:=2) (f:=[(2,2),(3,1),(100823,1)]) (.cons pr2 (.cons pr3 (.cons pr100823 .nil))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
