module
public import TrillionPrimes36
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr27463441 : Nat.Prime 27463441 :=
  certified_prime (a:=21) (f:=[(2,4),(3,1),(5,1),(41,1),(2791,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr41 (.cons pr2791 .nil))))) (by decide +kernel)
theorem pr28088521 : Nat.Prime 28088521 :=
  certified_prime (a:=11) (f:=[(2,3),(3,1),(5,1),(23,1),(10177,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr23 (.cons pr10177 .nil))))) (by decide +kernel)
theorem pr29822711 : Nat.Prime 29822711 :=
  certified_prime (a:=7) (f:=[(2,1),(5,1),(1033,1),(2887,1)]) (.cons pr2 (.cons pr5 (.cons pr1033 (.cons pr2887 .nil)))) (by decide +kernel)
theorem pr30879001 : Nat.Prime 30879001 :=
  certified_prime (a:=7) (f:=[(2,3),(3,2),(5,3),(47,1),(73,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr47 (.cons pr73 .nil))))) (by decide +kernel)
theorem pr33160499 : Nat.Prime 33160499 :=
  certified_prime (a:=2) (f:=[(2,1),(7,1),(419,1),(5653,1)]) (.cons pr2 (.cons pr7 (.cons pr419 (.cons pr5653 .nil)))) (by decide +kernel)
theorem pr33872011 : Nat.Prime 33872011 :=
  certified_prime (a:=3) (f:=[(2,1),(3,1),(5,1),(541,1),(2087,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr541 (.cons pr2087 .nil))))) (by decide +kernel)
theorem pr37317307 : Nat.Prime 37317307 :=
  certified_prime (a:=2) (f:=[(2,1),(3,1),(13,1),(478427,1)]) (.cons pr2 (.cons pr3 (.cons pr13 (.cons pr478427 .nil)))) (by decide +kernel)
theorem pr38648833 : Nat.Prime 38648833 :=
  certified_prime (a:=5) (f:=[(2,10),(3,1),(23,1),(547,1)]) (.cons pr2 (.cons pr3 (.cons pr23 (.cons pr547 .nil)))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
