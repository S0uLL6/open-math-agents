module
public import TrillionPrimes51
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr5054798897 : Nat.Prime 5054798897 :=
  certified_prime (a:=3) (f:=[(2,4),(7,1),(449,1),(100517,1)]) (.cons pr2 (.cons pr7 (.cons pr449 (.cons pr100517 .nil)))) (by decide +kernel)
theorem pr5295503599 : Nat.Prime 5295503599 :=
  certified_prime (a:=3) (f:=[(2,1),(3,1),(7,3),(11,1),(233921,1)]) (.cons pr2 (.cons pr3 (.cons pr7 (.cons pr11 (.cons pr233921 .nil))))) (by decide +kernel)
theorem pr5323671173 : Nat.Prime 5323671173 :=
  certified_prime (a:=2) (f:=[(2,2),(23,1),(29,1),(367,1),(5437,1)]) (.cons pr2 (.cons pr23 (.cons pr29 (.cons pr367 (.cons pr5437 .nil))))) (by decide +kernel)
theorem pr6541504447 : Nat.Prime 6541504447 :=
  certified_prime (a:=3) (f:=[(2,1),(3,1),(1090250741,1)]) (.cons pr2 (.cons pr3 (.cons pr1090250741 .nil))) (by decide +kernel)
theorem pr6855138229 : Nat.Prime 6855138229 :=
  certified_prime (a:=6) (f:=[(2,2),(3,1),(461,1),(1239179,1)]) (.cons pr2 (.cons pr3 (.cons pr461 (.cons pr1239179 .nil)))) (by decide +kernel)
theorem pr7048240711 : Nat.Prime 7048240711 :=
  certified_prime (a:=3) (f:=[(2,1),(3,1),(5,1),(7,1),(41,1),(479,1),(1709,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr7 (.cons pr41 (.cons pr479 (.cons pr1709 .nil))))))) (by decide +kernel)
theorem pr7305475769 : Nat.Prime 7305475769 :=
  certified_prime (a:=3) (f:=[(2,3),(499,1),(1830029,1)]) (.cons pr2 (.cons pr499 (.cons pr1830029 .nil))) (by decide +kernel)
theorem pr7469031197 : Nat.Prime 7469031197 :=
  certified_prime (a:=2) (f:=[(2,2),(11,1),(37,1),(1229,1),(3733,1)]) (.cons pr2 (.cons pr11 (.cons pr37 (.cons pr1229 (.cons pr3733 .nil))))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
