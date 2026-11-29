module
public import TrillionPrimes18
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr478171 : Nat.Prime 478171 :=
  certified_prime (a:=3) (f:=[(2,1),(3,3),(5,1),(7,1),(11,1),(23,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr7 (.cons pr11 (.cons pr23 .nil)))))) (by decide +kernel)
theorem pr478427 : Nat.Prime 478427 :=
  certified_prime (a:=2) (f:=[(2,1),(13,1),(18401,1)]) (.cons pr2 (.cons pr13 (.cons pr18401 .nil))) (by decide +kernel)
theorem pr484577 : Nat.Prime 484577 :=
  certified_prime (a:=3) (f:=[(2,5),(19,1),(797,1)]) (.cons pr2 (.cons pr19 (.cons pr797 .nil))) (by decide +kernel)
theorem pr494719 : Nat.Prime 494719 :=
  certified_prime (a:=6) (f:=[(2,1),(3,1),(7,1),(11779,1)]) (.cons pr2 (.cons pr3 (.cons pr7 (.cons pr11779 .nil)))) (by decide +kernel)
theorem pr500249 : Nat.Prime 500249 :=
  certified_prime (a:=3) (f:=[(2,3),(7,1),(8933,1)]) (.cons pr2 (.cons pr7 (.cons pr8933 .nil))) (by decide +kernel)
theorem pr536311 : Nat.Prime 536311 :=
  certified_prime (a:=33) (f:=[(2,1),(3,2),(5,1),(59,1),(101,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr59 (.cons pr101 .nil))))) (by decide +kernel)
theorem pr544627 : Nat.Prime 544627 :=
  certified_prime (a:=2) (f:=[(2,1),(3,2),(79,1),(383,1)]) (.cons pr2 (.cons pr3 (.cons pr79 (.cons pr383 .nil)))) (by decide +kernel)
theorem pr554207 : Nat.Prime 554207 :=
  certified_prime (a:=5) (f:=[(2,1),(487,1),(569,1)]) (.cons pr2 (.cons pr487 (.cons pr569 .nil))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
