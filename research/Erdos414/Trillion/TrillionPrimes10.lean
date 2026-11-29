module
public import TrillionPrimes09
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr120067 : Nat.Prime 120067 :=
  certified_prime (a:=3) (f:=[(2,1),(3,1),(20011,1)]) (.cons pr2 (.cons pr3 (.cons pr20011 .nil))) (by decide +kernel)
theorem pr122579 : Nat.Prime 122579 :=
  certified_prime (a:=2) (f:=[(2,1),(167,1),(367,1)]) (.cons pr2 (.cons pr167 (.cons pr367 .nil))) (by decide +kernel)
theorem pr124181 : Nat.Prime 124181 :=
  certified_prime (a:=2) (f:=[(2,2),(5,1),(7,1),(887,1)]) (.cons pr2 (.cons pr5 (.cons pr7 (.cons pr887 .nil)))) (by decide +kernel)
theorem pr125617 : Nat.Prime 125617 :=
  certified_prime (a:=5) (f:=[(2,4),(3,1),(2617,1)]) (.cons pr2 (.cons pr3 (.cons pr2617 .nil))) (by decide +kernel)
theorem pr125789 : Nat.Prime 125789 :=
  certified_prime (a:=2) (f:=[(2,2),(13,1),(41,1),(59,1)]) (.cons pr2 (.cons pr13 (.cons pr41 (.cons pr59 .nil)))) (by decide +kernel)
theorem pr126743 : Nat.Prime 126743 :=
  certified_prime (a:=5) (f:=[(2,1),(7,1),(11,1),(823,1)]) (.cons pr2 (.cons pr7 (.cons pr11 (.cons pr823 .nil)))) (by decide +kernel)
theorem pr133571 : Nat.Prime 133571 :=
  certified_prime (a:=2) (f:=[(2,1),(5,1),(19,2),(37,1)]) (.cons pr2 (.cons pr5 (.cons pr19 (.cons pr37 .nil)))) (by decide +kernel)
theorem pr137573 : Nat.Prime 137573 :=
  certified_prime (a:=2) (f:=[(2,2),(163,1),(211,1)]) (.cons pr2 (.cons pr163 (.cons pr211 .nil))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
