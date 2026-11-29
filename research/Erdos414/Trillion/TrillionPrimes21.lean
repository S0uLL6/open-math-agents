module
public import TrillionPrimes20
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr647579 : Nat.Prime 647579 :=
  certified_prime (a:=2) (f:=[(2,1),(323789,1)]) (.cons pr2 (.cons pr323789 .nil)) (by decide +kernel)
theorem pr655693 : Nat.Prime 655693 :=
  certified_prime (a:=2) (f:=[(2,2),(3,1),(101,1),(541,1)]) (.cons pr2 (.cons pr3 (.cons pr101 (.cons pr541 .nil)))) (by decide +kernel)
theorem pr673429 : Nat.Prime 673429 :=
  certified_prime (a:=2) (f:=[(2,2),(3,1),(7,1),(8017,1)]) (.cons pr2 (.cons pr3 (.cons pr7 (.cons pr8017 .nil)))) (by decide +kernel)
theorem pr712429 : Nat.Prime 712429 :=
  certified_prime (a:=2) (f:=[(2,2),(3,1),(59369,1)]) (.cons pr2 (.cons pr3 (.cons pr59369 .nil))) (by decide +kernel)
theorem pr724309 : Nat.Prime 724309 :=
  certified_prime (a:=6) (f:=[(2,2),(3,1),(13,1),(4643,1)]) (.cons pr2 (.cons pr3 (.cons pr13 (.cons pr4643 .nil)))) (by decide +kernel)
theorem pr741667 : Nat.Prime 741667 :=
  certified_prime (a:=2) (f:=[(2,1),(3,1),(71,1),(1741,1)]) (.cons pr2 (.cons pr3 (.cons pr71 (.cons pr1741 .nil)))) (by decide +kernel)
theorem pr752053 : Nat.Prime 752053 :=
  certified_prime (a:=2) (f:=[(2,2),(3,1),(7,2),(1279,1)]) (.cons pr2 (.cons pr3 (.cons pr7 (.cons pr1279 .nil)))) (by decide +kernel)
theorem pr768259 : Nat.Prime 768259 :=
  certified_prime (a:=2) (f:=[(2,1),(3,3),(41,1),(347,1)]) (.cons pr2 (.cons pr3 (.cons pr41 (.cons pr347 .nil)))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
