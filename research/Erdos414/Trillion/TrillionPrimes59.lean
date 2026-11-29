module
public import TrillionPrimes58
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr100085018023 : Nat.Prime 100085018023 :=
  certified_prime (a:=3) (f:=[(2,1),(3,2),(11,1),(29,1),(17430341,1)]) (.cons pr2 (.cons pr3 (.cons pr11 (.cons pr29 (.cons pr17430341 .nil))))) (by decide +kernel)
theorem pr100085018027 : Nat.Prime 100085018027 :=
  certified_prime (a:=2) (f:=[(2,1),(7,1),(58321,1),(122579,1)]) (.cons pr2 (.cons pr7 (.cons pr58321 (.cons pr122579 .nil)))) (by decide +kernel)
theorem pr111205575587 : Nat.Prime 111205575587 :=
  certified_prime (a:=5) (f:=[(2,1),(7,1),(937,1),(8477327,1)]) (.cons pr2 (.cons pr7 (.cons pr937 (.cons pr8477327 .nil)))) (by decide +kernel)
theorem pr125106272549 : Nat.Prime 125106272549 :=
  certified_prime (a:=2) (f:=[(2,2),(31276568137,1)]) (.cons pr2 (.cons pr31276568137 .nil)) (by decide +kernel)
theorem pr125106272569 : Nat.Prime 125106272569 :=
  certified_prime (a:=7) (f:=[(2,3),(3,2),(17,1),(613,1),(166739,1)]) (.cons pr2 (.cons pr3 (.cons pr17 (.cons pr613 (.cons pr166739 .nil))))) (by decide +kernel)
theorem pr125106272581 : Nat.Prime 125106272581 :=
  certified_prime (a:=2) (f:=[(2,2),(3,1),(5,1),(2085104543,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr2085104543 .nil)))) (by decide +kernel)
theorem pr125106272617 : Nat.Prime 125106272617 :=
  certified_prime (a:=5) (f:=[(2,3),(3,1),(13,1),(19,1),(79,1),(267143,1)]) (.cons pr2 (.cons pr3 (.cons pr13 (.cons pr19 (.cons pr79 (.cons pr267143 .nil)))))) (by decide +kernel)
theorem pr125106272671 : Nat.Prime 125106272671 :=
  certified_prime (a:=3) (f:=[(2,1),(3,1),(5,1),(17,1),(83,1),(331,1),(8929,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr17 (.cons pr83 (.cons pr331 (.cons pr8929 .nil))))))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
