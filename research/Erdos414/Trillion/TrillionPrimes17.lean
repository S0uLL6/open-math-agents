module
public import TrillionPrimes16
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr346091 : Nat.Prime 346091 :=
  certified_prime (a:=6) (f:=[(2,1),(5,1),(53,1),(653,1)]) (.cons pr2 (.cons pr5 (.cons pr53 (.cons pr653 .nil)))) (by decide +kernel)
theorem pr358811 : Nat.Prime 358811 :=
  certified_prime (a:=2) (f:=[(2,1),(5,1),(53,1),(677,1)]) (.cons pr2 (.cons pr5 (.cons pr53 (.cons pr677 .nil)))) (by decide +kernel)
theorem pr376631 : Nat.Prime 376631 :=
  certified_prime (a:=23) (f:=[(2,1),(5,1),(37663,1)]) (.cons pr2 (.cons pr5 (.cons pr37663 .nil))) (by decide +kernel)
theorem pr378817 : Nat.Prime 378817 :=
  certified_prime (a:=5) (f:=[(2,6),(3,1),(1973,1)]) (.cons pr2 (.cons pr3 (.cons pr1973 .nil))) (by decide +kernel)
theorem pr383029 : Nat.Prime 383029 :=
  certified_prime (a:=2) (f:=[(2,2),(3,1),(59,1),(541,1)]) (.cons pr2 (.cons pr3 (.cons pr59 (.cons pr541 .nil)))) (by decide +kernel)
theorem pr386227 : Nat.Prime 386227 :=
  certified_prime (a:=2) (f:=[(2,1),(3,2),(43,1),(499,1)]) (.cons pr2 (.cons pr3 (.cons pr43 (.cons pr499 .nil)))) (by decide +kernel)
theorem pr397981 : Nat.Prime 397981 :=
  certified_prime (a:=17) (f:=[(2,2),(3,3),(5,1),(11,1),(67,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr11 (.cons pr67 .nil))))) (by decide +kernel)
theorem pr405689 : Nat.Prime 405689 :=
  certified_prime (a:=3) (f:=[(2,3),(17,1),(19,1),(157,1)]) (.cons pr2 (.cons pr17 (.cons pr19 (.cons pr157 .nil)))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
