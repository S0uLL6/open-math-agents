module
public import TrillionPrimes60
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr166808363539 : Nat.Prime 166808363539 :=
  certified_prime (a:=3) (f:=[(2,1),(3,1),(8317,1),(3342719,1)]) (.cons pr2 (.cons pr3 (.cons pr8317 (.cons pr3342719 .nil)))) (by decide +kernel)
theorem pr166808363569 : Nat.Prime 166808363569 :=
  certified_prime (a:=31) (f:=[(2,4),(3,1),(7,1),(11,1),(449,1),(100517,1)]) (.cons pr2 (.cons pr3 (.cons pr7 (.cons pr11 (.cons pr449 (.cons pr100517 .nil)))))) (by decide +kernel)
theorem pr166808363591 : Nat.Prime 166808363591 :=
  certified_prime (a:=7) (f:=[(2,1),(5,1),(11,1),(2351,1),(645019,1)]) (.cons pr2 (.cons pr5 (.cons pr11 (.cons pr2351 (.cons pr645019 .nil))))) (by decide +kernel)
theorem pr200170036111 : Nat.Prime 200170036111 :=
  certified_prime (a:=11) (f:=[(2,1),(3,1),(5,1),(11,1),(383,1),(1583749,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr11 (.cons pr383 (.cons pr1583749 .nil)))))) (by decide +kernel)
theorem pr250212545069 : Nat.Prime 250212545069 :=
  certified_prime (a:=2) (f:=[(2,2),(17,1),(131,1),(28088521,1)]) (.cons pr2 (.cons pr17 (.cons pr131 (.cons pr28088521 .nil)))) (by decide +kernel)
theorem pr250212545087 : Nat.Prime 250212545087 :=
  certified_prime (a:=5) (f:=[(2,1),(7,1),(1193,1),(14980993,1)]) (.cons pr2 (.cons pr7 (.cons pr1193 (.cons pr14980993 .nil)))) (by decide +kernel)
theorem pr250212545111 : Nat.Prime 250212545111 :=
  certified_prime (a:=11) (f:=[(2,1),(5,1),(11,1),(349,1),(6517649,1)]) (.cons pr2 (.cons pr5 (.cons pr11 (.cons pr349 (.cons pr6517649 .nil))))) (by decide +kernel)
theorem pr250212545263 : Nat.Prime 250212545263 :=
  certified_prime (a:=5) (f:=[(2,1),(3,3),(37313,1),(124181,1)]) (.cons pr2 (.cons pr3 (.cons pr37313 (.cons pr124181 .nil)))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
