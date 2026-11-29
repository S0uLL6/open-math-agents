module
public import TrillionPrimes28
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr2911903 : Nat.Prime 2911903 :=
  certified_prime (a:=5) (f:=[(2,1),(3,1),(7,1),(19,1),(41,1),(89,1)]) (.cons pr2 (.cons pr3 (.cons pr7 (.cons pr19 (.cons pr41 (.cons pr89 .nil)))))) (by decide +kernel)
theorem pr3114343 : Nat.Prime 3114343 :=
  certified_prime (a:=3) (f:=[(2,1),(3,3),(7,2),(11,1),(107,1)]) (.cons pr2 (.cons pr3 (.cons pr7 (.cons pr11 (.cons pr107 .nil))))) (by decide +kernel)
theorem pr3128791 : Nat.Prime 3128791 :=
  certified_prime (a:=3) (f:=[(2,1),(3,1),(5,1),(7,1),(47,1),(317,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr7 (.cons pr47 (.cons pr317 .nil)))))) (by decide +kernel)
theorem pr3342719 : Nat.Prime 3342719 :=
  certified_prime (a:=7) (f:=[(2,1),(1671359,1)]) (.cons pr2 (.cons pr1671359 .nil)) (by decide +kernel)
theorem pr3431353 : Nat.Prime 3431353 :=
  certified_prime (a:=5) (f:=[(2,3),(3,1),(142973,1)]) (.cons pr2 (.cons pr3 (.cons pr142973 .nil))) (by decide +kernel)
theorem pr3450113 : Nat.Prime 3450113 :=
  certified_prime (a:=3) (f:=[(2,8),(13477,1)]) (.cons pr2 (.cons pr13477 .nil)) (by decide +kernel)
theorem pr3494369 : Nat.Prime 3494369 :=
  certified_prime (a:=3) (f:=[(2,5),(109199,1)]) (.cons pr2 (.cons pr109199 .nil)) (by decide +kernel)
theorem pr3510277 : Nat.Prime 3510277 :=
  certified_prime (a:=2) (f:=[(2,2),(3,1),(7,1),(11,1),(29,1),(131,1)]) (.cons pr2 (.cons pr3 (.cons pr7 (.cons pr11 (.cons pr29 (.cons pr131 .nil)))))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
